#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <sys/stat.h>
#include <time.h>
#include <stdbool.h>

// 常量定义
#define SM3_BLOCK_SIZE 64
#define SM3_DIGEST_SIZE 32
#define COLLISION_TEST_COUNT 10000  // 抗碰撞测试组数
#define AVALANCHE_TEST_ROUNDS 5     // 雪崩效应测试轮数

// 初始向量
static const uint32_t IV[8] = {
    0x7380166F, 0x4914B2B9, 0x172442D7, 0xDA8A0600,
    0xA96F30BC, 0x163138AA, 0xE38DEE4D, 0xB0FB0E4E
};

// 循环左移
#define ROTL(x, n) (((x) << (n)) | ((x) >> (32 - (n))))

// 压缩函数（修复xor关键字冲突：替换为^）
#define FF0(x, y, z) ((x) ^ (y) ^ (z))
#define FF1(x, y, z) (((x) & (y)) | ((x) & (z)) | ((y) & (z)))
#define GG0(x, y, z) ((x) ^ (y) ^ (z))
#define GG1(x, y, z) (((x) & (y)) | ((~(x)) & (z)))

// 置换函数
#define P0(x) ((x) ^ ROTL(x, 9) ^ ROTL(x, 17))
#define P1(x) ((x) ^ ROTL(x, 15) ^ ROTL(x, 23))

// 常量Tj
static const uint32_t T[64] = {
    0x79CC4519, 0x79CC4519, 0x79CC4519, 0x79CC4519,
    0x79CC4519, 0x79CC4519, 0x79CC4519, 0x79CC4519,
    0x79CC4519, 0x79CC4519, 0x79CC4519, 0x79CC4519,
    0x79CC4519, 0x79CC4519, 0x79CC4519, 0x79CC4519,
    0x7A879D8A, 0x7A879D8A, 0x7A879D8A, 0x7A879D8A,
    0x7A879D8A, 0x7A879D8A, 0x7A879D8A, 0x7A879D8A,
    0x7A879D8A, 0x7A879D8A, 0x7A879D8A, 0x7A879D8A,
    0x7A879D8A, 0x7A879D8A, 0x7A879D8A, 0x7A879D8A,
    0x7A879D8A, 0x7A879D8A, 0x7A879D8A, 0x7A879D8A,
    0x7A879D8A, 0x7A879D8A, 0x7A879D8A, 0x7A879D8A,
    0x7A879D8A, 0x7A879D8A, 0x7A879D8A, 0x7A879D8A,
    0x7A879D8A, 0x7A879D8A, 0x7A879D8A, 0x7A879D8A,
    0x7A879D8A, 0x7A879D8A, 0x7A879D8A, 0x7A879D8A,
    0x7A879D8A, 0x7A879D8A, 0x7A879D8A, 0x7A879D8A,
    0x7A879D8A, 0x7A879D8A, 0x7A879D8A, 0x7A879D8A
};

// SM3上下文结构
typedef struct {
    uint32_t state[8];
    uint64_t total_len;
    uint8_t buffer[SM3_BLOCK_SIZE];
    size_t buffer_len;
} SM3_CTX;

// 哈希表节点（用于碰撞检测）
typedef struct HashNode {
    char hex[65];                  // 哈希值十六进制字符串
    uint8_t input[256];            // 对应的输入数据
    size_t input_len;              // 输入数据长度
    struct HashNode* next;         // 链表下一个节点
} HashNode;

// 哈希表（简化版，按哈希值前4字节哈希）
#define HASH_TABLE_SIZE 4096
HashNode* hash_table[HASH_TABLE_SIZE] = {NULL};

// 字节转字（大端）
static void be_bytes_to_words(const uint8_t *bytes, uint32_t *words, size_t num_words) {
    for (size_t i = 0; i < num_words; i++) {
        words[i] = ((uint32_t)bytes[4*i] << 24) |
                   ((uint32_t)bytes[4*i + 1] << 16) |
                   ((uint32_t)bytes[4*i + 2] << 8) |
                   ((uint32_t)bytes[4*i + 3]);
    }
}

// 字转字节（大端）
static void words_to_be_bytes(const uint32_t *words, uint8_t *bytes, size_t num_words) {
    for (size_t i = 0; i < num_words; i++) {
        bytes[4*i]     = (words[i] >> 24) & 0xFF;
        bytes[4*i + 1] = (words[i] >> 16) & 0xFF;
        bytes[4*i + 2] = (words[i] >> 8) & 0xFF;
        bytes[4*i + 3] = words[i] & 0xFF;
    }
}

// 消息扩展
static void message_expansion(const uint32_t *block, uint32_t *W, uint32_t *W1) {
    int j;
    for (j = 0; j < 16; j++) W[j] = block[j];
    for (j = 16; j < 68; j++) {
        W[j] = P1(W[j-16] ^ W[j-9] ^ ROTL(W[j-3], 15)) ^ 
               ROTL(W[j-13], 7) ^ W[j-6];
    }
    for (j = 0; j < 64; j++) W1[j] = W[j] ^ W[j+4];
}

// 压缩函数
static void compress_function(uint32_t state[8], const uint8_t block[SM3_BLOCK_SIZE]) {
    uint32_t W[68], W1[64];
    uint32_t A, B, C, D, E, F, G, H;
    uint32_t SS1, SS2, TT1, TT2;
    uint32_t block_words[16];
    int j;
    
    be_bytes_to_words(block, block_words, 16);
    message_expansion(block_words, W, W1);
    
    A = state[0]; B = state[1]; C = state[2]; D = state[3];
    E = state[4]; F = state[5]; G = state[6]; H = state[7];
    
    for (j = 0; j < 64; j++) {
        uint32_t T_j = T[j];
        SS1 = ROTL(ROTL(A, 12) + E + ROTL(T_j, j), 7);
        SS2 = SS1 ^ ROTL(A, 12);
        
        if (j < 16) {
            TT1 = FF0(A, B, C) + D + SS2 + W1[j];
            TT2 = GG0(E, F, G) + H + SS1 + W[j];
        } else {
            TT1 = FF1(A, B, C) + D + SS2 + W1[j];
            TT2 = GG1(E, F, G) + H + SS1 + W[j];
        }
        
        D = C; C = ROTL(B, 9); B = A; A = TT1;
        H = G; G = ROTL(F, 19); F = E; E = P0(TT2);
    }
    
    state[0] ^= A; state[1] ^= B; state[2] ^= C; state[3] ^= D;
    state[4] ^= E; state[5] ^= F; state[6] ^= G; state[7] ^= H;
}

// SM3初始化
void sm3_init(SM3_CTX *ctx) {
    if (!ctx) return;
    memcpy(ctx->state, IV, sizeof(IV));
    ctx->total_len = 0;
    ctx->buffer_len = 0;
    memset(ctx->buffer, 0, SM3_BLOCK_SIZE);
}

// SM3更新
void sm3_update(SM3_CTX *ctx, const uint8_t *data, size_t len) {
    if (!ctx || !data || len == 0) return;
    
    ctx->total_len += len;
    if (ctx->buffer_len > 0) {
        size_t copy_len = SM3_BLOCK_SIZE - ctx->buffer_len;
        if (len < copy_len) copy_len = len;
        memcpy(ctx->buffer + ctx->buffer_len, data, copy_len);
        ctx->buffer_len += copy_len;
        data += copy_len;
        len -= copy_len;
        
        if (ctx->buffer_len == SM3_BLOCK_SIZE) {
            compress_function(ctx->state, ctx->buffer);
            ctx->buffer_len = 0;
        }
    }
    
    while (len >= SM3_BLOCK_SIZE) {
        compress_function(ctx->state, data);
        data += SM3_BLOCK_SIZE;
        len -= SM3_BLOCK_SIZE;
    }
    
    if (len > 0) {
        memcpy(ctx->buffer, data, len);
        ctx->buffer_len = len;
    }
}

// SM3结束
void sm3_final(SM3_CTX *ctx, uint8_t digest[SM3_DIGEST_SIZE]) {
    if (!ctx || !digest) return;
    
    size_t pad_len;
    uint64_t bit_len = ctx->total_len * 8;
    
    ctx->buffer[ctx->buffer_len] = 0x80;
    ctx->buffer_len++;
    
    if (ctx->buffer_len > SM3_BLOCK_SIZE - 8) {
        pad_len = SM3_BLOCK_SIZE - ctx->buffer_len;
        memset(ctx->buffer + ctx->buffer_len, 0, pad_len);
        compress_function(ctx->state, ctx->buffer);
        ctx->buffer_len = 0;
    }
    
    pad_len = SM3_BLOCK_SIZE - 8 - ctx->buffer_len;
    memset(ctx->buffer + ctx->buffer_len, 0, pad_len);
    
    for (int i = 0; i < 8; i++) {
        ctx->buffer[SM3_BLOCK_SIZE - 1 - i] = (bit_len >> (i * 8)) & 0xFF;
    }
    
    compress_function(ctx->state, ctx->buffer);
    words_to_be_bytes(ctx->state, digest, 8);
    memset(ctx, 0, sizeof(SM3_CTX));
}

// 便捷接口
void sm3_hash(const uint8_t *data, size_t len, uint8_t digest[SM3_DIGEST_SIZE]) {
    SM3_CTX ctx;
    sm3_init(&ctx);
    sm3_update(&ctx, data, len);
    sm3_final(&ctx, digest);
}

// 转换为十六进制字符串
void sm3_digest_to_hex(const uint8_t digest[SM3_DIGEST_SIZE], char *hex_str) {
    static const char hex_chars[] = "0123456789abcdef";
    for (int i = 0; i < SM3_DIGEST_SIZE; i++) {
        hex_str[2*i] = hex_chars[(digest[i] >> 4) & 0x0F];
        hex_str[2*i + 1] = hex_chars[digest[i] & 0x0F];
    }
    hex_str[2 * SM3_DIGEST_SIZE] = '\0';
}

// 从文件读取数据计算SM3哈希
void sm3_hash_file(const char *filename, uint8_t digest[SM3_DIGEST_SIZE]) {
    FILE *file = fopen(filename, "rb");
    if (!file) {
        perror("无法打开文件");
        memset(digest, 0, SM3_DIGEST_SIZE);
        return;
    }

    SM3_CTX ctx;
    sm3_init(&ctx);
    uint8_t buffer[SM3_BLOCK_SIZE * 16];
    size_t len;

    while ((len = fread(buffer, 1, sizeof(buffer), file)) > 0) {
        sm3_update(&ctx, buffer, len);
    }

    sm3_final(&ctx, digest);
    fclose(file);
}

// ====================== 新增测试功能 ======================

// 生成随机长度（16-256字节）的随机输入
static void generate_random_input(uint8_t *input, size_t *len) {
    *len = 16 + (rand() % 241);  // 16~256字节
    for (size_t i = 0; i < *len; i++) {
        input[i] = rand() & 0xFF;  // 0~255随机字节
    }
}

// 哈希值哈希函数（用于哈希表索引）
static uint32_t hash_hex(const char *hex) {
    uint32_t hash = 0;
    for (int i = 0; i < 8; i++) {  // 取前4字节（8个十六进制字符）计算哈希
        hash = (hash << 4) | (hex[i] >= 'a' ? (hex[i] - 'a' + 10) : (hex[i] - '0'));
    }
    return hash % HASH_TABLE_SIZE;
}

// 检查哈希碰撞并插入哈希表
static bool check_collision(const char *hex, const uint8_t *input, size_t input_len) {
    uint32_t idx = hash_hex(hex);
    HashNode *node = hash_table[idx];
    
    // 遍历链表检查是否存在相同哈希值
    while (node) {
        if (strcmp(node->hex, hex) == 0) {
            // 哈希值相同，检查输入是否不同（真正碰撞）
            if (node->input_len != input_len || memcmp(node->input, input, input_len) != 0) {
                printf("===== 发现哈希碰撞 =====\n");
                printf("碰撞哈希值: %s\n", hex);
                printf("输入1长度: %lu, 输入2长度: %lu\n", (unsigned long)node->input_len, (unsigned long)input_len);
                printf("输入1前16字节: ");
                for (size_t i = 0; i < 16 && i < node->input_len; i++) 
                    printf("%02x ", node->input[i]);
                printf("\n输入2前16字节: ");
                for (size_t i = 0; i < 16 && i < input_len; i++) 
                    printf("%02x ", input[i]);
                printf("\n");
                return true;
            }
            // 相同输入，非碰撞
            return false;
        }
        node = node->next;
    }
    
    // 无碰撞，插入哈希表
    HashNode *new_node = (HashNode*)malloc(sizeof(HashNode));
    strcpy(new_node->hex, hex);
    memcpy(new_node->input, input, input_len);
    new_node->input_len = input_len;
    new_node->next = hash_table[idx];
    hash_table[idx] = new_node;
    return false;
}

// 释放哈希表内存
static void free_hash_table() {
    for (int i = 0; i < HASH_TABLE_SIZE; i++) {
        HashNode *node = hash_table[i];
        while (node) {
            HashNode *tmp = node;
            node = node->next;
            free(tmp);
        }
        hash_table[i] = NULL;
    }
}

// 抗碰撞性测试
void collision_test() {
    printf("=== 抗碰撞性测试（%d组随机输入）===\n", COLLISION_TEST_COUNT);
    srand((unsigned int)time(NULL));  // 初始化随机数种子
    uint8_t input[256];
    size_t input_len;
    uint8_t digest[SM3_DIGEST_SIZE];
    char hex[65];
    bool collision_found = false;
    
    // 清空哈希表
    free_hash_table();
    
    for (int i = 0; i < COLLISION_TEST_COUNT; i++) {
        // 生成随机输入
        generate_random_input(input, &input_len);
        // 计算SM3哈希
        sm3_hash(input, input_len, digest);
        sm3_digest_to_hex(digest, hex);
        // 检查碰撞
        if (check_collision(hex, input, input_len)) {
            collision_found = true;
            break;
        }
        // 每1000组打印进度
        if ((i + 1) % 1000 == 0) {
            printf("已测试 %d 组，未发现碰撞\n", i + 1);
        }
    }
    
    if (!collision_found) {
        printf("基于 %d 组随机样本测试，未检测到哈希碰撞，符合抗碰撞性基本要求\n\n", COLLISION_TEST_COUNT);
    } else {
        printf("测试终止：发现哈希碰撞！\n\n");
    }
    free_hash_table();
}

// 统计两个哈希值的比特差异数
static int count_bit_diff(const uint8_t *digest1, const uint8_t *digest2) {
    int diff = 0;
    for (int i = 0; i < SM3_DIGEST_SIZE; i++) {
        uint8_t xor_val = digest1[i] ^ digest2[i];  // 修复xor关键字冲突：重命名为xor_val
        // 统计单个字节中1的个数（比特差异数）
        while (xor_val) {
            diff += xor_val & 1;
            xor_val >>= 1;
        }
    }
    return diff;
}

// 翻转指定位置的比特（字节索引：0~18，比特索引：0~7）
static void flip_bit(uint8_t *input, int byte_idx, int bit_idx) {
    input[byte_idx] ^= (1 << bit_idx);
}

// 雪崩效应测试
void avalanche_test() {
    printf("=== 雪崩效应测试（%d轮）===\n", AVALANCHE_TEST_ROUNDS);
    // 原始输入："sm3_avalanche_test_2024"（19字节）
    uint8_t original_input[] = "sm3_avalanche_test_2024";
    size_t input_len = strlen((char*)original_input);
    uint8_t h0[SM3_DIGEST_SIZE], h1[SM3_DIGEST_SIZE];
    char h0_hex[65], h1_hex[65];
    int total_diff = 0;
    
    // 计算原始哈希值H0
    sm3_hash(original_input, input_len, h0);
    sm3_digest_to_hex(h0, h0_hex);
    printf("原始输入: %s\n", original_input);
    printf("原始哈希H0: %s\n\n", h0_hex);
    
    // 定义5轮测试的比特翻转位置（字节索引，比特索引）
    int flip_positions[AVALANCHE_TEST_ROUNDS][2] = {
        {0, 0},   // 第0字节第0比特
        {3, 4},   // 第3字节第4比特
        {7, 7},   // 第7字节第7比特
        {12, 2},  // 第12字节第2比特
        {18, 5}   // 第18字节第5比特
    };
    
    for (int i = 0; i < AVALANCHE_TEST_ROUNDS; i++) {
        // 复制原始输入并翻转指定比特
        uint8_t modified_input[20];
        memcpy(modified_input, original_input, input_len);
        int byte_idx = flip_positions[i][0];
        int bit_idx = flip_positions[i][1];
        flip_bit(modified_input, byte_idx, bit_idx);
        
        // 计算修改后哈希值H1
        sm3_hash(modified_input, input_len, h1);
        sm3_digest_to_hex(h1, h1_hex);
        
        // 统计比特差异
        int diff_bits = count_bit_diff(h0, h1);
        total_diff += diff_bits;
        
        // 打印本轮结果（修复格式化输出警告）
        printf("第%d轮测试:\n", i + 1);
        printf("  翻转位置: 第%d字节第%d比特\n", byte_idx, bit_idx);
        printf("  修改后输入: %s\n", modified_input);
        printf("  修改后哈希H1: %s\n", h1_hex);
        printf("  H0与H1比特差异数: %d (标准要求≥128)\n\n", diff_bits);
    }
    
    // 计算平均差异比特数
    float avg_diff = (float)total_diff / AVALANCHE_TEST_ROUNDS;
    printf("平均比特差异数: %.1f\n", avg_diff);
    printf("测试结论: %s（标准要求≥128）\n\n", 
           avg_diff >= 128 ? "符合雪崩效应要求" : "不符合雪崩效应要求");
}

// 边界用例验证（保留原有功能，修复size_t格式化）
void test_boundary_cases() {
    printf("=== 边界用例验证 ===\n\n");
    
    // 用例1: 空文件输入
    uint8_t digest1[SM3_DIGEST_SIZE];
    char hex1[2 * SM3_DIGEST_SIZE + 1];
    sm3_hash_file("empty.txt", digest1);
    sm3_digest_to_hex(digest1, hex1);
    printf("用例1: 空文件输入\n");
    printf("自研算法输出: %s\n", hex1);
    printf("预期OpenSSL输出: 1ab21d8355cfa17f8e61194831e81a8f22bec8c728fefb747ed035eb5082aa2b\n\n");

    // 用例2: 1字节输入（"a"）
    const uint8_t input2[] = "a";
    uint8_t digest2[SM3_DIGEST_SIZE];
    char hex2[2 * SM3_DIGEST_SIZE + 1];
    sm3_hash(input2, sizeof(input2) - 1, digest2);
    sm3_digest_to_hex(digest2, hex2);
    printf("用例2: 1字节输入（\"a\"）\n");
    printf("自研算法输出: %s\n", hex2);
    printf("预期OpenSSL输出: 623476ac18f65a2909e43c5c46f049157f3d9a7a098980d97c47733e099c5164\n\n");

    // 用例3: 448bit输入（56个'a'）
    uint8_t input3[56];
    memset(input3, 'a', 56);
    uint8_t digest3[SM3_DIGEST_SIZE];
    char hex3[2 * SM3_DIGEST_SIZE + 1];
    sm3_hash(input3, 56, digest3);
    sm3_digest_to_hex(digest3, hex3);
    printf("用例3: 448bit输入（56个'a'）\n");
    printf("自研算法输出: %s\n", hex3);
    printf("预期OpenSSL输出: d1eec71060e0a071a06c7e3f8f9c3c7d63c980168ebf684fd110b24b1756543a\n\n");

    // 用例4: 多分组输入（1024字节数据）
    uint8_t input4[1024];
    memset(input4, 'b', 1024);
    uint8_t digest4[SM3_DIGEST_SIZE];
    char hex4[2 * SM3_DIGEST_SIZE + 1];
    sm3_hash(input4, 1024, digest4);
    sm3_digest_to_hex(digest4, hex4);
    printf("用例4: 多分组输入（1024字节数据）\n");
    printf("自研算法输出: %s\n", hex4);
    printf("预期OpenSSL输出: 可通过命令生成1024个'b'后计算SM3获取\n\n");
}

// 主函数
int main() {
    printf("SM3哈希算法完整测试\n");
    printf("====================\n\n");
    
    // 1. 原有基础测试
    printf("--- 基础功能测试 ---\n\n");
    // 测试1: 空消息
    uint8_t digest1[SM3_DIGEST_SIZE];
    char hex1[2 * SM3_DIGEST_SIZE + 1];
    sm3_hash(NULL, 0, digest1);
    sm3_digest_to_hex(digest1, hex1);
    printf("空消息哈希: %s\n", hex1);
    printf("标准结果:   1ab21d8355cfa17f8e61194831e81a8f22bec8c728fefb747ed035eb5082aa2b\n\n");
    
    // 测试2: "abc"
    const char *test2 = "abc";
    uint8_t digest2[SM3_DIGEST_SIZE];
    char hex2[2 * SM3_DIGEST_SIZE + 1];
    sm3_hash((const uint8_t*)test2, strlen(test2), digest2);
    sm3_digest_to_hex(digest2, hex2);
    printf("\"abc\"哈希:  %s\n", hex2);
    printf("标准结果:   66c7f0f462eeedd9d1f2d46bdc10e4e24167c4875cf2f7a2297da02b8f4ba8e0\n\n");
    
    // 测试3: 分块更新
    printf("分块更新测试:\n");
    SM3_CTX ctx;
    uint8_t digest4[SM3_DIGEST_SIZE];
    char hex4[2 * SM3_DIGEST_SIZE + 1];
    sm3_init(&ctx);
    sm3_update(&ctx, (const uint8_t*)"Hello, ", 7);
    sm3_update(&ctx, (const uint8_t*)"World!", 6);
    sm3_final(&ctx, digest4);
    sm3_digest_to_hex(digest4, hex4);
    printf("分块哈希:   %s\n\n", hex4);
    
    // 2. 边界用例测试
    test_boundary_cases();
    
    // 3. 抗碰撞性测试
    collision_test();
    
    // 4. 雪崩效应测试
    avalanche_test();
    
    return 0;
}
