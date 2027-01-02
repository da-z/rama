#ifndef RUNE_VK_H
#define RUNE_VK_H

// Minimal ABI-exact Vulkan 1.1 + KHR_surface + KHR_swapchain declarations for x86-64 Linux.
// Zero external vulkan-headers package required; links directly against libvulkan.so.1.

#include <stddef.h>
#include <stdint.h>

#define VK_VERSION_1_0 1
#define VK_API_VERSION_1_1 ((1U << 22) | (1U << 12))
#define VK_MAKE_VERSION(maj, min, pat) (((maj) << 22) | ((min) << 12) | (pat))

typedef uint32_t VkBool32;
typedef uint32_t VkFlags;
typedef uint64_t VkDeviceSize;
typedef int32_t VkResult;

typedef struct VkInstance_T *VkInstance;
typedef struct VkPhysicalDevice_T *VkPhysicalDevice;
typedef struct VkDevice_T *VkDevice;
typedef struct VkQueue_T *VkQueue;
typedef struct VkCommandBuffer_T *VkCommandBuffer;

typedef uint64_t VkSemaphore;
typedef uint64_t VkFence;
typedef uint64_t VkDeviceMemory;
typedef uint64_t VkBuffer;
typedef uint64_t VkImage;
typedef uint64_t VkImageView;
typedef uint64_t VkShaderModule;
typedef uint64_t VkPipelineCache;
typedef uint64_t VkPipelineLayout;
typedef uint64_t VkRenderPass;
typedef uint64_t VkPipeline;
typedef uint64_t VkDescriptorSetLayout;
typedef uint64_t VkSampler;
typedef uint64_t VkDescriptorPool;
typedef uint64_t VkDescriptorSet;
typedef uint64_t VkFramebuffer;
typedef uint64_t VkCommandPool;
typedef uint64_t VkSurfaceKHR;
typedef uint64_t VkSwapchainKHR;

typedef struct VkAllocationCallbacks VkAllocationCallbacks;
typedef void (*PFN_vkVoidFunction)(void);
typedef PFN_vkVoidFunction (*PFN_vkGetInstanceProcAddr)(VkInstance, const char *);

#define VK_NULL_HANDLE 0
#define VK_TRUE 1U
#define VK_FALSE 0U
#define VK_SUCCESS 0
#define VK_SUBOPTIMAL_KHR 1000001003
#define VK_ERROR_OUT_OF_DATE_KHR (-1000001004)
#define VK_WHOLE_SIZE (~0ULL)
#define VK_QUEUE_FAMILY_IGNORED (~0U)
#define VK_SUBPASS_EXTERNAL (~0U)

// VkStructureType
#define VK_STRUCTURE_TYPE_APPLICATION_INFO 0
#define VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO 1
#define VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO 2
#define VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO 3
#define VK_STRUCTURE_TYPE_SUBMIT_INFO 4
#define VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO 5
#define VK_STRUCTURE_TYPE_FENCE_CREATE_INFO 8
#define VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO 9
#define VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO 12
#define VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO 14
#define VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO 15
#define VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO 16
#define VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO 18
#define VK_STRUCTURE_TYPE_PIPELINE_VERTEX_INPUT_STATE_CREATE_INFO 19
#define VK_STRUCTURE_TYPE_PIPELINE_INPUT_ASSEMBLY_STATE_CREATE_INFO 20
#define VK_STRUCTURE_TYPE_PIPELINE_VIEWPORT_STATE_CREATE_INFO 22
#define VK_STRUCTURE_TYPE_PIPELINE_RASTERIZATION_STATE_CREATE_INFO 23
#define VK_STRUCTURE_TYPE_PIPELINE_MULTISAMPLE_STATE_CREATE_INFO 24
#define VK_STRUCTURE_TYPE_PIPELINE_COLOR_BLEND_STATE_CREATE_INFO 26
#define VK_STRUCTURE_TYPE_PIPELINE_DYNAMIC_STATE_CREATE_INFO 27
#define VK_STRUCTURE_TYPE_GRAPHICS_PIPELINE_CREATE_INFO 28
#define VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO 30
#define VK_STRUCTURE_TYPE_SAMPLER_CREATE_INFO 31
#define VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO 32
#define VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO 33
#define VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO 34
#define VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET 35
#define VK_STRUCTURE_TYPE_FRAMEBUFFER_CREATE_INFO 37
#define VK_STRUCTURE_TYPE_RENDER_PASS_CREATE_INFO 38
#define VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO 39
#define VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO 40
#define VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO 42
#define VK_STRUCTURE_TYPE_RENDER_PASS_BEGIN_INFO 43
#define VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER 45
#define VK_STRUCTURE_TYPE_SWAPCHAIN_CREATE_INFO_KHR 1000001000
#define VK_STRUCTURE_TYPE_PRESENT_INFO_KHR 1000001001

// Formats
#define VK_FORMAT_R8_UNORM 9
#define VK_FORMAT_R8G8B8A8_UNORM 37
#define VK_FORMAT_R8G8B8A8_SRGB 43
#define VK_FORMAT_B8G8R8A8_UNORM 44
#define VK_FORMAT_B8G8R8A8_SRGB 50

// Color spaces & present modes
#define VK_COLOR_SPACE_SRGB_NONLINEAR_KHR 0
#define VK_PRESENT_MODE_FIFO_KHR 2

// Queue / device / memory / buffer / image flags
#define VK_QUEUE_GRAPHICS_BIT 0x00000001U
#define VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU 2U
#define VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT 0x00000001U
#define VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT 0x00000002U
#define VK_MEMORY_PROPERTY_HOST_COHERENT_BIT 0x00000004U
#define VK_SHARING_MODE_EXCLUSIVE 0U
#define VK_BUFFER_USAGE_TRANSFER_SRC_BIT 0x00000001U
#define VK_BUFFER_USAGE_TRANSFER_DST_BIT 0x00000002U
#define VK_BUFFER_USAGE_STORAGE_BUFFER_BIT 0x00000020U
#define VK_IMAGE_TYPE_2D 1U
#define VK_IMAGE_VIEW_TYPE_2D 1U
#define VK_IMAGE_TILING_OPTIMAL 0U
#define VK_SAMPLE_COUNT_1_BIT 1U
#define VK_IMAGE_USAGE_TRANSFER_SRC_BIT 0x00000001U
#define VK_IMAGE_USAGE_TRANSFER_DST_BIT 0x00000002U
#define VK_IMAGE_USAGE_SAMPLED_BIT 0x00000004U
#define VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT 0x00000010U
#define VK_IMAGE_ASPECT_COLOR_BIT 0x00000001U
#define VK_COMPOSITE_ALPHA_OPAQUE_BIT_KHR 0x00000001U

// Layouts
#define VK_IMAGE_LAYOUT_UNDEFINED 0U
#define VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL 2U
#define VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL 5U
#define VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL 6U
#define VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL 7U
#define VK_IMAGE_LAYOUT_PRESENT_SRC_KHR 1000001002U

// Pipeline & render pass enums
#define VK_ATTACHMENT_LOAD_OP_CLEAR 1U
#define VK_ATTACHMENT_STORE_OP_STORE 0U
#define VK_ATTACHMENT_LOAD_OP_DONT_CARE 2U
#define VK_ATTACHMENT_STORE_OP_DONT_CARE 1U
#define VK_PIPELINE_BIND_POINT_GRAPHICS 0U
#define VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT 0x00000001U
#define VK_PIPELINE_STAGE_FRAGMENT_SHADER_BIT 0x00000080U
#define VK_PIPELINE_STAGE_COLOR_ATTACHMENT_OUTPUT_BIT 0x00000400U
#define VK_PIPELINE_STAGE_TRANSFER_BIT 0x00001000U
#define VK_ACCESS_SHADER_READ_BIT 0x00000020U
#define VK_ACCESS_COLOR_ATTACHMENT_WRITE_BIT 0x00000100U
#define VK_ACCESS_TRANSFER_READ_BIT 0x00000800U
#define VK_ACCESS_TRANSFER_WRITE_BIT 0x00001000U
#define VK_ACCESS_HOST_READ_BIT 0x00002000U
#define VK_PIPELINE_STAGE_HOST_BIT 0x00004000U
#define VK_STRUCTURE_TYPE_MEMORY_BARRIER 46
#define VK_COMPOSITE_ALPHA_PRE_MULTIPLIED_BIT_KHR 0x00000002U
#define VK_COMPOSITE_ALPHA_POST_MULTIPLIED_BIT_KHR 0x00000004U
#define VK_COMPOSITE_ALPHA_INHERIT_BIT_KHR 0x00000008U
#define VK_SHADER_STAGE_VERTEX_BIT 0x00000001U
#define VK_SHADER_STAGE_FRAGMENT_BIT 0x00000010U
#define VK_PRIMITIVE_TOPOLOGY_TRIANGLE_LIST 3U
#define VK_POLYGON_MODE_FILL 0U
#define VK_CULL_MODE_NONE 0U
#define VK_FRONT_FACE_CLOCKWISE 1U
#define VK_BLEND_FACTOR_ONE 1U
#define VK_BLEND_FACTOR_SRC_ALPHA 6U
#define VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA 7U
#define VK_BLEND_OP_ADD 0U
#define VK_COLOR_COMPONENT_ALL 0x0000000FU
#define VK_DYNAMIC_STATE_VIEWPORT 0U
#define VK_DYNAMIC_STATE_SCISSOR 1U
#define VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER 1U
#define VK_DESCRIPTOR_TYPE_STORAGE_BUFFER 7U
#define VK_FILTER_LINEAR 1U
#define VK_SAMPLER_MIPMAP_MODE_NEAREST 0U
#define VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE 2U
#define VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT 0x00000002U
#define VK_COMMAND_BUFFER_LEVEL_PRIMARY 0U
#define VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT 0x00000001U
#define VK_SUBPASS_CONTENTS_INLINE 0U
#define VK_FENCE_CREATE_SIGNALED_BIT 0x00000001U

typedef struct { int32_t x, y; } VkOffset2D;
typedef struct { int32_t x, y, z; } VkOffset3D;
typedef struct { uint32_t width, height; } VkExtent2D;
typedef struct { uint32_t width, height, depth; } VkExtent3D;
typedef struct { VkOffset2D offset; VkExtent2D extent; } VkRect2D;
typedef struct { float x, y, width, height, minDepth, maxDepth; } VkViewport;

typedef struct {
    uint32_t sType; const void *pNext;
    const char *pApplicationName; uint32_t applicationVersion;
    const char *pEngineName; uint32_t engineVersion;
    uint32_t apiVersion;
} VkApplicationInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    const VkApplicationInfo *pApplicationInfo;
    uint32_t enabledLayerCount; const char *const *ppEnabledLayerNames;
    uint32_t enabledExtensionCount; const char *const *ppEnabledExtensionNames;
} VkInstanceCreateInfo;

typedef struct {
    uint32_t apiVersion, driverVersion, vendorID, deviceID, deviceType;
    char deviceName[256];
    uint8_t pipelineCacheUUID[16];
    _Alignas(8) uint8_t limits[504];
    uint8_t sparseProperties[20];
} VkPhysicalDeviceProperties;

_Static_assert(offsetof(VkPhysicalDeviceProperties, limits) == 296, "VkPhysicalDeviceProperties.limits offset");
_Static_assert(sizeof(VkPhysicalDeviceProperties) == 824, "VkPhysicalDeviceProperties size");

typedef struct {
    uint32_t sType; const void *pNext;
    VkFlags srcAccessMask, dstAccessMask;
} VkMemoryBarrier;

typedef struct {
    VkFlags queueFlags;
    uint32_t queueCount;
    uint32_t timestampValidBits;
    VkExtent3D minImageTransferGranularity;
} VkQueueFamilyProperties;

typedef struct { VkFlags propertyFlags; uint32_t heapIndex; } VkMemoryType;
typedef struct { VkDeviceSize size; VkFlags flags; } VkMemoryHeap;
typedef struct {
    uint32_t memoryTypeCount; VkMemoryType memoryTypes[32];
    uint32_t memoryHeapCount; VkMemoryHeap memoryHeaps[16];
} VkPhysicalDeviceMemoryProperties;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t queueFamilyIndex; uint32_t queueCount;
    const float *pQueuePriorities;
} VkDeviceQueueCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t queueCreateInfoCount; const VkDeviceQueueCreateInfo *pQueueCreateInfos;
    uint32_t enabledLayerCount; const char *const *ppEnabledLayerNames;
    uint32_t enabledExtensionCount; const char *const *ppEnabledExtensionNames;
    const void *pEnabledFeatures;
} VkDeviceCreateInfo;

typedef struct {
    uint32_t minImageCount, maxImageCount;
    VkExtent2D currentExtent, minImageExtent, maxImageExtent;
    uint32_t maxImageArrayLayers;
    VkFlags supportedTransforms, currentTransform, supportedCompositeAlpha, supportedUsageFlags;
} VkSurfaceCapabilitiesKHR;

typedef struct { uint32_t format, colorSpace; } VkSurfaceFormatKHR;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    VkSurfaceKHR surface;
    uint32_t minImageCount, imageFormat, imageColorSpace;
    VkExtent2D imageExtent;
    uint32_t imageArrayLayers; VkFlags imageUsage;
    uint32_t imageSharingMode, queueFamilyIndexCount;
    const uint32_t *pQueueFamilyIndices;
    VkFlags preTransform, compositeAlpha;
    uint32_t presentMode; VkBool32 clipped;
    VkSwapchainKHR oldSwapchain;
} VkSwapchainCreateInfoKHR;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    VkDeviceSize size; VkFlags usage; uint32_t sharingMode;
    uint32_t queueFamilyIndexCount; const uint32_t *pQueueFamilyIndices;
} VkBufferCreateInfo;

typedef struct {
    VkDeviceSize size, alignment; uint32_t memoryTypeBits;
} VkMemoryRequirements;

typedef struct {
    uint32_t sType; const void *pNext;
    VkDeviceSize allocationSize; uint32_t memoryTypeIndex;
} VkMemoryAllocateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t imageType, format; VkExtent3D extent;
    uint32_t mipLevels, arrayLayers, samples, tiling;
    VkFlags usage; uint32_t sharingMode, queueFamilyIndexCount;
    const uint32_t *pQueueFamilyIndices;
    uint32_t initialLayout;
} VkImageCreateInfo;

typedef struct { uint32_t r, g, b, a; } VkComponentMapping;
typedef struct {
    VkFlags aspectMask;
    uint32_t baseMipLevel, levelCount, baseArrayLayer, layerCount;
} VkImageSubresourceRange;
typedef struct {
    VkFlags aspectMask; uint32_t mipLevel, baseArrayLayer, layerCount;
} VkImageSubresourceLayers;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    VkImage image; uint32_t viewType, format;
    VkComponentMapping components;
    VkImageSubresourceRange subresourceRange;
} VkImageViewCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t magFilter, minFilter, mipmapMode;
    uint32_t addressModeU, addressModeV, addressModeW;
    float mipLodBias; VkBool32 anisotropyEnable; float maxAnisotropy;
    VkBool32 compareEnable; uint32_t compareOp;
    float minLod, maxLod; uint32_t borderColor;
    VkBool32 unnormalizedCoordinates;
} VkSamplerCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    size_t codeSize; const uint32_t *pCode;
} VkShaderModuleCreateInfo;

typedef struct {
    uint32_t binding, descriptorType, descriptorCount;
    VkFlags stageFlags; const VkSampler *pImmutableSamplers;
} VkDescriptorSetLayoutBinding;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t bindingCount; const VkDescriptorSetLayoutBinding *pBindings;
} VkDescriptorSetLayoutCreateInfo;

typedef struct { VkFlags stageFlags; uint32_t offset, size; } VkPushConstantRange;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t setLayoutCount; const VkDescriptorSetLayout *pSetLayouts;
    uint32_t pushConstantRangeCount; const VkPushConstantRange *pPushConstantRanges;
} VkPipelineLayoutCreateInfo;

typedef struct { uint32_t type, descriptorCount; } VkDescriptorPoolSize;
typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t maxSets, poolSizeCount; const VkDescriptorPoolSize *pPoolSizes;
} VkDescriptorPoolCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext;
    VkDescriptorPool descriptorPool; uint32_t descriptorSetCount;
    const VkDescriptorSetLayout *pSetLayouts;
} VkDescriptorSetAllocateInfo;

typedef struct { VkBuffer buffer; VkDeviceSize offset, range; } VkDescriptorBufferInfo;
typedef struct { VkSampler sampler; VkImageView imageView; uint32_t imageLayout; } VkDescriptorImageInfo;

typedef struct {
    uint32_t sType; const void *pNext;
    VkDescriptorSet dstSet; uint32_t dstBinding, dstArrayElement;
    uint32_t descriptorCount, descriptorType;
    const VkDescriptorImageInfo *pImageInfo;
    const VkDescriptorBufferInfo *pBufferInfo;
    const void *pTexelBufferView;
} VkWriteDescriptorSet;

typedef struct {
    VkFlags flags; uint32_t format, samples, loadOp, storeOp, stencilLoadOp, stencilStoreOp;
    uint32_t initialLayout, finalLayout;
} VkAttachmentDescription;
typedef struct { uint32_t attachment, layout; } VkAttachmentReference;
typedef struct {
    VkFlags flags; uint32_t pipelineBindPoint;
    uint32_t inputAttachmentCount; const VkAttachmentReference *pInputAttachments;
    uint32_t colorAttachmentCount; const VkAttachmentReference *pColorAttachments;
    const VkAttachmentReference *pResolveAttachments;
    const VkAttachmentReference *pDepthStencilAttachment;
    uint32_t preserveAttachmentCount; const uint32_t *pPreserveAttachments;
} VkSubpassDescription;
typedef struct {
    uint32_t srcSubpass, dstSubpass;
    VkFlags srcStageMask, dstStageMask, srcAccessMask, dstAccessMask, dependencyFlags;
} VkSubpassDependency;
typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t attachmentCount; const VkAttachmentDescription *pAttachments;
    uint32_t subpassCount; const VkSubpassDescription *pSubpasses;
    uint32_t dependencyCount; const VkSubpassDependency *pDependencies;
} VkRenderPassCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    VkRenderPass renderPass; uint32_t attachmentCount;
    const VkImageView *pAttachments; uint32_t width, height, layers;
} VkFramebufferCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    VkFlags stage; VkShaderModule module; const char *pName;
    const void *pSpecializationInfo;
} VkPipelineShaderStageCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t vertexBindingDescriptionCount; const void *pVertexBindingDescriptions;
    uint32_t vertexAttributeDescriptionCount; const void *pVertexAttributeDescriptions;
} VkPipelineVertexInputStateCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t topology; VkBool32 primitiveRestartEnable;
} VkPipelineInputAssemblyStateCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t viewportCount; const VkViewport *pViewports;
    uint32_t scissorCount; const VkRect2D *pScissors;
} VkPipelineViewportStateCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    VkBool32 depthClampEnable, rasterizerDiscardEnable;
    uint32_t polygonMode; VkFlags cullMode; uint32_t frontFace;
    VkBool32 depthBiasEnable; float depthBiasConstantFactor, depthBiasClamp, depthBiasSlopeFactor;
    float lineWidth;
} VkPipelineRasterizationStateCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t rasterizationSamples; VkBool32 sampleShadingEnable; float minSampleShading;
    const uint32_t *pSampleMask; VkBool32 alphaToCoverageEnable, alphaToOneEnable;
} VkPipelineMultisampleStateCreateInfo;

typedef struct {
    VkBool32 blendEnable;
    uint32_t srcColorBlendFactor, dstColorBlendFactor, colorBlendOp;
    uint32_t srcAlphaBlendFactor, dstAlphaBlendFactor, alphaBlendOp;
    VkFlags colorWriteMask;
} VkPipelineColorBlendAttachmentState;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    VkBool32 logicOpEnable; uint32_t logicOp;
    uint32_t attachmentCount; const VkPipelineColorBlendAttachmentState *pAttachments;
    float blendConstants[4];
} VkPipelineColorBlendStateCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t dynamicStateCount; const uint32_t *pDynamicStates;
} VkPipelineDynamicStateCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags;
    uint32_t stageCount; const VkPipelineShaderStageCreateInfo *pStages;
    const VkPipelineVertexInputStateCreateInfo *pVertexInputState;
    const VkPipelineInputAssemblyStateCreateInfo *pInputAssemblyState;
    const void *pTessellationState;
    const VkPipelineViewportStateCreateInfo *pViewportState;
    const VkPipelineRasterizationStateCreateInfo *pRasterizationState;
    const VkPipelineMultisampleStateCreateInfo *pMultisampleState;
    const void *pDepthStencilState;
    const VkPipelineColorBlendStateCreateInfo *pColorBlendState;
    const VkPipelineDynamicStateCreateInfo *pDynamicState;
    VkPipelineLayout layout; VkRenderPass renderPass; uint32_t subpass;
    VkPipeline basePipelineHandle; int32_t basePipelineIndex;
} VkGraphicsPipelineCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags; uint32_t queueFamilyIndex;
} VkCommandPoolCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext;
    VkCommandPool commandPool; uint32_t level, commandBufferCount;
} VkCommandBufferAllocateInfo;

typedef struct {
    uint32_t sType; const void *pNext; VkFlags flags; const void *pInheritanceInfo;
} VkCommandBufferBeginInfo;

typedef union { float float32[4]; int32_t int32[4]; uint32_t uint32[4]; } VkClearColorValue;
typedef union { VkClearColorValue color; struct { float depth; uint32_t stencil; } depthStencil; } VkClearValue;

typedef struct {
    uint32_t sType; const void *pNext;
    VkRenderPass renderPass; VkFramebuffer framebuffer;
    VkRect2D renderArea; uint32_t clearValueCount; const VkClearValue *pClearValues;
} VkRenderPassBeginInfo;

typedef struct {
    uint32_t sType; const void *pNext;
    VkFlags srcAccessMask, dstAccessMask;
    uint32_t oldLayout, newLayout, srcQueueFamilyIndex, dstQueueFamilyIndex;
    VkImage image; VkImageSubresourceRange subresourceRange;
} VkImageMemoryBarrier;

typedef struct {
    VkDeviceSize bufferOffset; uint32_t bufferRowLength, bufferImageHeight;
    VkImageSubresourceLayers imageSubresource;
    VkOffset3D imageOffset; VkExtent3D imageExtent;
} VkBufferImageCopy;

typedef struct { uint32_t sType; const void *pNext; VkFlags flags; } VkSemaphoreCreateInfo;
typedef struct { uint32_t sType; const void *pNext; VkFlags flags; } VkFenceCreateInfo;

typedef struct {
    uint32_t sType; const void *pNext;
    uint32_t waitSemaphoreCount; const VkSemaphore *pWaitSemaphores;
    const VkFlags *pWaitDstStageMask;
    uint32_t commandBufferCount; const VkCommandBuffer *pCommandBuffers;
    uint32_t signalSemaphoreCount; const VkSemaphore *pSignalSemaphores;
} VkSubmitInfo;

typedef struct {
    uint32_t sType; const void *pNext;
    uint32_t waitSemaphoreCount; const VkSemaphore *pWaitSemaphores;
    uint32_t swapchainCount; const VkSwapchainKHR *pSwapchains;
    const uint32_t *pImageIndices; VkResult *pResults;
} VkPresentInfoKHR;

// Direct libvulkan.so.1 core + KHR functions
extern VkResult vkCreateInstance(const VkInstanceCreateInfo *, const VkAllocationCallbacks *, VkInstance *);
extern void vkDestroyInstance(VkInstance, const VkAllocationCallbacks *);
extern VkResult vkEnumeratePhysicalDevices(VkInstance, uint32_t *, VkPhysicalDevice *);
extern void vkGetPhysicalDeviceProperties(VkPhysicalDevice, VkPhysicalDeviceProperties *);
extern void vkGetPhysicalDeviceQueueFamilyProperties(VkPhysicalDevice, uint32_t *, VkQueueFamilyProperties *);
extern void vkGetPhysicalDeviceMemoryProperties(VkPhysicalDevice, VkPhysicalDeviceMemoryProperties *);
extern VkResult vkCreateDevice(VkPhysicalDevice, const VkDeviceCreateInfo *, const VkAllocationCallbacks *, VkDevice *);
extern void vkDestroyDevice(VkDevice, const VkAllocationCallbacks *);
extern void vkGetDeviceQueue(VkDevice, uint32_t, uint32_t, VkQueue *);
extern VkResult vkDeviceWaitIdle(VkDevice);
extern VkResult vkQueueWaitIdle(VkQueue);
extern VkResult vkQueueSubmit(VkQueue, uint32_t, const VkSubmitInfo *, VkFence);

extern void vkDestroySurfaceKHR(VkInstance, VkSurfaceKHR, const VkAllocationCallbacks *);
extern VkResult vkGetPhysicalDeviceSurfaceSupportKHR(VkPhysicalDevice, uint32_t, VkSurfaceKHR, VkBool32 *);
extern VkResult vkGetPhysicalDeviceSurfaceCapabilitiesKHR(VkPhysicalDevice, VkSurfaceKHR, VkSurfaceCapabilitiesKHR *);
extern VkResult vkGetPhysicalDeviceSurfaceFormatsKHR(VkPhysicalDevice, VkSurfaceKHR, uint32_t *, VkSurfaceFormatKHR *);
extern VkResult vkCreateSwapchainKHR(VkDevice, const VkSwapchainCreateInfoKHR *, const VkAllocationCallbacks *, VkSwapchainKHR *);
extern void vkDestroySwapchainKHR(VkDevice, VkSwapchainKHR, const VkAllocationCallbacks *);
extern VkResult vkGetSwapchainImagesKHR(VkDevice, VkSwapchainKHR, uint32_t *, VkImage *);
extern VkResult vkAcquireNextImageKHR(VkDevice, VkSwapchainKHR, uint64_t, VkSemaphore, VkFence, uint32_t *);
extern VkResult vkQueuePresentKHR(VkQueue, const VkPresentInfoKHR *);

extern VkResult vkCreateBuffer(VkDevice, const VkBufferCreateInfo *, const VkAllocationCallbacks *, VkBuffer *);
extern void vkDestroyBuffer(VkDevice, VkBuffer, const VkAllocationCallbacks *);
extern void vkGetBufferMemoryRequirements(VkDevice, VkBuffer, VkMemoryRequirements *);
extern VkResult vkBindBufferMemory(VkDevice, VkBuffer, VkDeviceMemory, VkDeviceSize);
extern VkResult vkCreateImage(VkDevice, const VkImageCreateInfo *, const VkAllocationCallbacks *, VkImage *);
extern void vkDestroyImage(VkDevice, VkImage, const VkAllocationCallbacks *);
extern void vkGetImageMemoryRequirements(VkDevice, VkImage, VkMemoryRequirements *);
extern VkResult vkBindImageMemory(VkDevice, VkImage, VkDeviceMemory, VkDeviceSize);
extern VkResult vkCreateImageView(VkDevice, const VkImageViewCreateInfo *, const VkAllocationCallbacks *, VkImageView *);
extern void vkDestroyImageView(VkDevice, VkImageView, const VkAllocationCallbacks *);
extern VkResult vkCreateSampler(VkDevice, const VkSamplerCreateInfo *, const VkAllocationCallbacks *, VkSampler *);
extern void vkDestroySampler(VkDevice, VkSampler, const VkAllocationCallbacks *);
extern VkResult vkAllocateMemory(VkDevice, const VkMemoryAllocateInfo *, const VkAllocationCallbacks *, VkDeviceMemory *);
extern void vkFreeMemory(VkDevice, VkDeviceMemory, const VkAllocationCallbacks *);
extern VkResult vkMapMemory(VkDevice, VkDeviceMemory, VkDeviceSize, VkDeviceSize, VkFlags, void **);
extern void vkUnmapMemory(VkDevice, VkDeviceMemory);

extern VkResult vkCreateShaderModule(VkDevice, const VkShaderModuleCreateInfo *, const VkAllocationCallbacks *, VkShaderModule *);
extern void vkDestroyShaderModule(VkDevice, VkShaderModule, const VkAllocationCallbacks *);
extern VkResult vkCreateDescriptorSetLayout(VkDevice, const VkDescriptorSetLayoutCreateInfo *, const VkAllocationCallbacks *, VkDescriptorSetLayout *);
extern void vkDestroyDescriptorSetLayout(VkDevice, VkDescriptorSetLayout, const VkAllocationCallbacks *);
extern VkResult vkCreatePipelineLayout(VkDevice, const VkPipelineLayoutCreateInfo *, const VkAllocationCallbacks *, VkPipelineLayout *);
extern void vkDestroyPipelineLayout(VkDevice, VkPipelineLayout, const VkAllocationCallbacks *);
extern VkResult vkCreateDescriptorPool(VkDevice, const VkDescriptorPoolCreateInfo *, const VkAllocationCallbacks *, VkDescriptorPool *);
extern void vkDestroyDescriptorPool(VkDevice, VkDescriptorPool, const VkAllocationCallbacks *);
extern VkResult vkAllocateDescriptorSets(VkDevice, const VkDescriptorSetAllocateInfo *, VkDescriptorSet *);
extern void vkUpdateDescriptorSets(VkDevice, uint32_t, const VkWriteDescriptorSet *, uint32_t, const void *);
extern VkResult vkCreateRenderPass(VkDevice, const VkRenderPassCreateInfo *, const VkAllocationCallbacks *, VkRenderPass *);
extern void vkDestroyRenderPass(VkDevice, VkRenderPass, const VkAllocationCallbacks *);
extern VkResult vkCreateFramebuffer(VkDevice, const VkFramebufferCreateInfo *, const VkAllocationCallbacks *, VkFramebuffer *);
extern void vkDestroyFramebuffer(VkDevice, VkFramebuffer, const VkAllocationCallbacks *);
extern VkResult vkCreateGraphicsPipelines(VkDevice, VkPipelineCache, uint32_t, const VkGraphicsPipelineCreateInfo *, const VkAllocationCallbacks *, VkPipeline *);
extern void vkDestroyPipeline(VkDevice, VkPipeline, const VkAllocationCallbacks *);
extern VkResult vkCreateCommandPool(VkDevice, const VkCommandPoolCreateInfo *, const VkAllocationCallbacks *, VkCommandPool *);
extern void vkDestroyCommandPool(VkDevice, VkCommandPool, const VkAllocationCallbacks *);
extern VkResult vkAllocateCommandBuffers(VkDevice, const VkCommandBufferAllocateInfo *, VkCommandBuffer *);
extern VkResult vkResetCommandBuffer(VkCommandBuffer, VkFlags);
extern VkResult vkBeginCommandBuffer(VkCommandBuffer, const VkCommandBufferBeginInfo *);
extern VkResult vkEndCommandBuffer(VkCommandBuffer);
extern void vkCmdPipelineBarrier(VkCommandBuffer, VkFlags, VkFlags, VkFlags, uint32_t, const void *, uint32_t, const void *, uint32_t, const VkImageMemoryBarrier *);
extern void vkCmdCopyBufferToImage(VkCommandBuffer, VkBuffer, VkImage, uint32_t, uint32_t, const VkBufferImageCopy *);
extern void vkCmdCopyImageToBuffer(VkCommandBuffer, VkImage, uint32_t, VkBuffer, uint32_t, const VkBufferImageCopy *);
extern void vkCmdBeginRenderPass(VkCommandBuffer, const VkRenderPassBeginInfo *, uint32_t);
extern void vkCmdEndRenderPass(VkCommandBuffer);
extern void vkCmdBindPipeline(VkCommandBuffer, uint32_t, VkPipeline);
extern void vkCmdBindDescriptorSets(VkCommandBuffer, uint32_t, VkPipelineLayout, uint32_t, uint32_t, const VkDescriptorSet *, uint32_t, const uint32_t *);
extern void vkCmdSetViewport(VkCommandBuffer, uint32_t, uint32_t, const VkViewport *);
extern void vkCmdSetScissor(VkCommandBuffer, uint32_t, uint32_t, const VkRect2D *);
extern void vkCmdPushConstants(VkCommandBuffer, VkPipelineLayout, VkFlags, uint32_t, uint32_t, const void *);
extern void vkCmdDraw(VkCommandBuffer, uint32_t, uint32_t, uint32_t, uint32_t);
extern VkResult vkCreateSemaphore(VkDevice, const VkSemaphoreCreateInfo *, const VkAllocationCallbacks *, VkSemaphore *);
extern void vkDestroySemaphore(VkDevice, VkSemaphore, const VkAllocationCallbacks *);
extern VkResult vkCreateFence(VkDevice, const VkFenceCreateInfo *, const VkAllocationCallbacks *, VkFence *);
extern void vkDestroyFence(VkDevice, VkFence, const VkAllocationCallbacks *);
extern VkResult vkWaitForFences(VkDevice, uint32_t, const VkFence *, VkBool32, uint64_t);
extern VkResult vkResetFences(VkDevice, uint32_t, const VkFence *);

#endif
